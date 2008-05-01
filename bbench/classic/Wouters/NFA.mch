/*
* NFA est un automate à état fini non-déterministe
* L'automate à donc un nombre fini d'état. Cela est représenté par le paramètre de la machine donnant le nombre maximum d'états.
*/

MACHINE NFA(nfa_size_max)
CONSTRAINTS
	nfa_size_max : INTEGER & nfa_size_max > 0

SEES
	FA

CONSTANTS
	nfa_transition
PROPERTIES
	/*
	* nfa_transition est l'ensemble des valeurs possibles pour un arc d'une transition dans un automate non déterministe.
	* nfa_transition est donc l'union des valeurs "standardes" et des epsilons.
	*/
	nfa_transition <<: INTEGER * INTEGER &
	nfa_transition = interval \/  epsilon


VARIABLES
	nfa_states, nfa_finals, nfa_transitions, nfa_marks,
	eps_closure_simple, eps_closure,
	nfa_end_trans, nfa_end_path, nfa_end
	
INVARIANT
	/*
	* nfa_states est l'ensemble des états de l'automate. C'est un sous-ensemble de NATURAL.
	* On construit cet ensemble au fur et à mesure de telle sorte que les états sont tous numérotés à la suite à partir de 0
	*/
	nfa_states <: NATURAL &

	/*
	* nfa_finals est une relation entre les états de l'automate et l'ID du symbole (terminal d'une grammaire) accepté à cet état.
	* Si le couple (state|->sid) appartient à la relation, alors l'état state est un état final de l'automate qui reconnait alors à ce stade le terminal sid.
	* C'est une relation car un même état peut être final par rapport à plusieurs symboles (terminal de grammaire).
	* Toutefois lors de la construction de l'automate à partir de l'arbre syntaxique de l'expression régulière associée, le cas de figure ne peut pas se présenter.
	* Comme c'est une relation depuis l'ensemble des états, le domaine de la relation doit etre un sous-ensemble de celui des états.
	*/
	nfa_finals : NATURAL <-> INTEGER &
	dom(nfa_finals) <: nfa_states &

	/*
	* nfa_transitions représente les transitions entre les états.
	* Le couple ((start, value)|->end) appartenant à la relation indique qu'une transition depuis l'état start vers l'état end est possible avec une valeur value en entrée.
	* Si value appartient à l'ensemble epsilon, alors le couple représente une epsilon-transition
	* Le domaine du domaine, c'est à dire les états dont l'arcs est sortant est un sous-ensemble de celui des états
	* Le codomaine est l'ensemble des états possédant une transition entrant
	*/
	nfa_transitions : (NATURAL * nfa_transition) <-> NATURAL &
	dom(dom(nfa_transitions)) <: nfa_states &
	ran(nfa_transitions) <: nfa_states &

	/*
	* L'injection partielle nfa_marks représente le marquage d'un état
	* L'appartenance du couple (state|->mark) à la fonction indique que l'état state est marqué par mark.
	* Les marques peuvent avoir n'importe quelle valeur de l'ensemble INTEGER mais vont toujours par paire d'opposé.
	* e.g.: Si la marque +1 est présente, alors -1 est forcément présente, et réciproquement.
	*/
	nfa_marks : NATURAL >+> INTEGER  &
	dom(nfa_marks) <: nfa_states &

	/*
	* Pour tout couple (state_pos, mark) tel que state_pos est marqué par mark il existe un autre état state_neg marqué par l'opposé.
	* state_pos et state_neg sont forcément différents puisque nfa_marks est une injection (partielle).
	* nfa_marks est une injection (partielle) donc 2 états ne peuvent recevoir la même marque
	* => Le cardinal de la fonction nfa_marks est toujours divisible par 2.
	* Pour toute marque positive telle qu'un état est marqué par celle-ci
	* => Excatement un état possède cette marque
	* => Exactement un état possède la marque opposée
	*/
	!mm.(	mm:ran(nfa_marks) & mm>0
		=>
		card(nfa_marks|>{mm}) = 1 &
		card(nfa_marks|>{-mm}) = 1
	) &

	/*
	* Epsilon-fermeture simple d'un ensemble d'états
	* L'epsilon-fermeture classique d'un ensemble d'états est une fonction de l'ensemble de états dans l'ensemble de états.
	* Pour tout ensemble d'états S :
	* => La fermeture de S contient S
	* => Les états accessibles depuis un état de la fermetude de S par une epsilon-transition sont aussi dans la fermeture de S
	* Si states est un ensemble d'états :
	* -> L'ensemble des epsilon-transitions partant de ces états est :
	* (states * epsilon /\ dom(nfa_transitions)) <| nfa_transitions
	*/
	eps_closure_simple : POW(NATURAL) +-> POW(NATURAL) &
	!states.(	states:POW(NATURAL) & states<:nfa_states
			=> states <: eps_closure_simple(states)
	) &
	!states.(	states:POW(NATURAL) & states<:nfa_states
			=> eps_closure_simple(states) = states \/ ran((states * epsilon /\ dom(nfa_transitions)) <| nfa_transitions)
	)&
	
	/*
	* Epsilon-fermeture avec marques d'un ensemble d'états
	* L'epsilon-fermeture avec marques d'un ensemble d'états est une fonction de l'ensemble de états dans l'ensemble de états.
	* Pour tout ensemble d'états S :
	* => Epsilon-fermeture simple de S inclus l'epsilon-fermeture avec marques de S
	* => Pour tout couple d'état (pos, neg) marqués respectivement positivement et négativement par la même marques
	*    La fermeture simple de {pos, neg} n'est pas incluse dans la fermeture avec marques de S
	*/
	eps_closure : POW(NATURAL) +-> POW(NATURAL) &
	!states.(	states:POW(NATURAL) & states<:nfa_states
			=> eps_closure(states) <: eps_closure_simple(states)
	) &
	!(pos, neg, states).(	states:POW(NATURAL) & states<:nfa_states &
					pos:NATURAL & neg:NATURAL & pos:nfa_states & neg:nfa_states &
					#mm.(mm:INTEGER & mm>0 & (pos|->mm):nfa_marks & (neg|->-mm):nfa_marks) &
					{pos, neg} <: eps_closure_simple(states)
				=>
				eps_closure_simple({pos, neg}) /<: eps_closure(states)
	) &
	
	/*
	* Transition d'un ensemble d'états à partir d'une valeur en entrée
	* Ensemble des intervals contenant la valeur en entrée
	*	{ ii | #(ll, rr).(ll:INTEGER & rr:INTEGER & ii=(ll, rr) & ii:interval & ll<=value & value<=rr) }
	*/
	nfa_end_trans : POW(NATURAL) * INTEGER +-> POW(NATURAL) &
	!(states, value).(	states:POW(NATURAL) & states<:nfa_states & value:INTEGER
				=> nfa_end_trans(states, value) = eps_closure(
						ran( states * { ii | #(ll, rr).(ll:INTEGER & rr:INTEGER & ii=(ll, rr) & ii:interval & ll<=value & value<=rr) } <| nfa_transitions )
				)
	) &
	
	/*
	* Transition d'un ensemble d'états à partir d'une séquence en entrée.
	* Simule l'ensemble des chemins possible dans l'automate pour une entrée donnée.
	* La fonction associe à l'ensemble des états de départ l'ensemble des états accessibles dans l'automate pour l'entrée donnée.
	* La fonction est définie récursivement à l'aide de la fonction de transition au dessus.
	* La récursivité s'arrête lorsque la séquence en entrée est vide.
	*/
	nfa_end_path : POW(NATURAL) * input +-> POW(NATURAL) &
	!(start, data).(	start<:NATURAL & start<:nfa_states & data:input & data=[]
				=>
				nfa_end_path(start, data) = eps_closure(start)
	) &
	!(start, data).(	start<:NATURAL & start<:nfa_states & data:input & data/=[]
				=>
				nfa_end_path(start, data) = nfa_end_path(
									nfa_end_trans(
											eps_closure(start),
											first(data)
									),
									tail(data)
				)
	) &
	
	/*
	* Simulation de l'automate au regard des symboles reconnus
	* La fonction associe à un ensemble d'états de depart et à une séquence en entrée donnée les ID des symboles reconnus.
	*/
	nfa_end : POW(NATURAL) * input +-> POW(INTEGER) &
	!(states, data).(	states<:NATURAL & states<:nfa_states & data:input
				=>
				nfa_end(states, data) = ran( nfa_end_path(states, data) <| nfa_finals )
	)

INITIALISATION
	nfa_states, nfa_finals, nfa_transitions, nfa_marks,
	eps_closure_simple, eps_closure,
	nfa_end_trans, nfa_end_path, nfa_end
	:(
		nfa_states = {} &
		nfa_finals = {} &
		nfa_transitions = {} &
		nfa_marks = {} &

		/*
		* Réutilisation des hypothèses de l'invariant
		*/
		eps_closure_simple : POW(NATURAL) +-> POW(NATURAL) &
		!states.(	states:POW(NATURAL) & states<:nfa_states
				=> states <: eps_closure_simple(states)
		) &
		!states.(	states:POW(NATURAL) & states<:nfa_states
				=> eps_closure_simple(states) = states \/ ran((states * epsilon /\ dom(nfa_transitions)) <| nfa_transitions)
		)&
		
		eps_closure : POW(NATURAL) +-> POW(NATURAL) &
		!states.(	states:POW(NATURAL) & states<:nfa_states
					=> eps_closure(states) <: eps_closure_simple(states)
		) &
		!(pos, neg, states).(	states:POW(NATURAL) & states<:nfa_states &
								pos:NATURAL & neg:NATURAL & pos:nfa_states & neg:nfa_states &
								#mm.(mm:INTEGER & mm>0 & (pos|->mm):nfa_marks & (neg|->-mm):nfa_marks) &
								{pos, neg} <: eps_closure_simple(states)
								=>
								eps_closure_simple({pos, neg}) /<: eps_closure(states)
		) &
		
		nfa_end_trans : POW(NATURAL) * INTEGER +-> POW(NATURAL) &
		!(states, value).(	states:POW(NATURAL) & states<:nfa_states & value:INTEGER
					=> nfa_end_trans(states, value) = eps_closure(
							ran( states * { ii | #(ll, rr).(ll:INTEGER & rr:INTEGER & ii=(ll, rr) & ii:interval & ll<=value & value<=rr) } <| nfa_transitions )
					)
		) &
		
		nfa_end_path : POW(NATURAL) * input +-> POW(NATURAL) &
		!(start, data).(	start<:NATURAL & start<:nfa_states & data:input & data=[]
					=>
					nfa_end_path(start, data) = eps_closure(start)
		) &
		!(start, data).(	start<:NATURAL & start<:nfa_states & data:input & data/=[]
					=>
					nfa_end_path(start, data) = nfa_end_path(
										nfa_end_trans(
												eps_closure(start),
												first(data)
										),
										tail(data)
					)
		) &
		
		nfa_end : POW(NATURAL) * input +-> POW(INTEGER) &
		!(states, data).(	states<:NATURAL & states<:nfa_states & data:input
					=>
					nfa_end(states, data) = ran( nfa_end_path(states, data) <| nfa_finals )
		)
	)






OPERATIONS
	/*
	* Ajout à l'automate d'un nouvel état.
	* Le numéro du nouvel état est retourné.
	*/
	state <-- NFA_AddState =
	PRE
		card(nfa_states) < nfa_size_max &
		card(nfa_states) /: nfa_states
	THEN
		state, nfa_states,
		eps_closure_simple, eps_closure, nfa_end_trans, nfa_end_path, nfa_end
		:(
			state = card(nfa_states$0) &
			nfa_states = nfa_states$0 \/ {state} &

			/*
			* Réutilisation des hypothèses de l'invariant
			*/
			eps_closure_simple : POW(NATURAL) +-> POW(NATURAL) &
			!states.(states:POW(NATURAL) & states<:nfa_states => states <: eps_closure_simple(states) ) &
			!states.(states:POW(NATURAL) & states<:nfa_states => eps_closure_simple(states) = states \/ ran((states * epsilon /\ dom(nfa_transitions)) <| nfa_transitions))&

			eps_closure : POW(NATURAL) +-> POW(NATURAL) &
			!states.(states:POW(NATURAL) & states<:nfa_states => eps_closure(states) <: eps_closure_simple(states)) &
			!(pos, neg, states).(	states:POW(NATURAL) & states<:nfa_states &
						pos:NATURAL & neg:NATURAL & pos:nfa_states & neg:nfa_states &
						#mm.(mm:INTEGER & mm>0 & (pos|->mm):nfa_marks & (neg|->-mm):nfa_marks) &
						{pos, neg} <: eps_closure_simple(states)
						=>
						eps_closure_simple({pos, neg}) /<: eps_closure(states)) &
		
			nfa_end_trans : POW(NATURAL) * INTEGER +-> POW(NATURAL) &
			!(states, value).(states:POW(NATURAL) & states<:nfa_states & value:INTEGER => nfa_end_trans(states, value) = eps_closure(ran( states * { ii | #(ll, rr).(ll:INTEGER & rr:INTEGER & ii=(ll, rr) & ii:interval & ll<=value & value<=rr) } <| nfa_transitions ))) &
			nfa_end_path : POW(NATURAL) * input +-> POW(NATURAL) &
			!(start, data).(start<:NATURAL & start<:nfa_states & data:input & data=[] => nfa_end_path(start, data) = eps_closure(start)) &
			!(start, data).(start<:NATURAL & start<:nfa_states & data:input & data/=[] => nfa_end_path(start, data) = nfa_end_path(nfa_end_trans(eps_closure(start),first(data)),tail(data))) &
			nfa_end : POW(NATURAL) * input +-> POW(INTEGER) &
			!(states, data).(states<:NATURAL & states<:nfa_states & data:input => nfa_end(states, data) = ran( nfa_end_path(states, data) <| nfa_finals ))
		)
	END ;

	/*
	* Spécifie l'ID d'un symbol et un état.
	* L'état spécifié devient ainsi un état final de l'automate, l'automate reconnaissant alors à cet état le symbol.
	*/
	NFA_AddFinal(state, sid) =
	PRE
		state : nfa_states &
		sid : INTEGER
	THEN
		nfa_finals, nfa_end
		:(
			nfa_finals = nfa_finals$0 \/ { state |-> sid } &
			nfa_end : POW(NATURAL) * input +-> POW(INTEGER) &
			!(states, data).(states<:NATURAL & states<:nfa_states & data:input => nfa_end(states, data) = ran( nfa_end_path(states, data) <| nfa_finals ))
		)
	END ;

	/*
	* Ajoute une transition à l'automate.
	* La transition part de l'état start pour arrivé à l'état end et a pour valeur value.
	* Les états de doivent pas être marqués.
	*/
	NFA_AddTransition(start, end, value) =
	PRE
		start : nfa_states &
		end : nfa_states &
		value : nfa_transition &
		card({start}<|nfa_marks) = 0 &	/* start n'est pas marqué */
		card({end}<|nfa_marks) = 0		/* start n'est pas marqué */
	THEN
		nfa_transitions, eps_closure_simple, eps_closure, nfa_end_trans, nfa_end_path, nfa_end
		:(
			nfa_transitions = nfa_transitions$0 \/ {(start|->value)|->end} &

			/*
			* Réutilisation des hypothèses de l'invariant
			*/
			eps_closure_simple : POW(NATURAL) +-> POW(NATURAL) &
			!states.(states:POW(NATURAL) & states<:nfa_states => states <: eps_closure_simple(states) ) &
			!states.(states:POW(NATURAL) & states<:nfa_states => eps_closure_simple(states) = states \/ ran((states * epsilon /\ dom(nfa_transitions)) <| nfa_transitions))&

			eps_closure : POW(NATURAL) +-> POW(NATURAL) &
			!states.(states:POW(NATURAL) & states<:nfa_states => eps_closure(states) <: eps_closure_simple(states)) &
			!(pos, neg, states).(	states:POW(NATURAL) & states<:nfa_states &
						pos:NATURAL & neg:NATURAL & pos:nfa_states & neg:nfa_states &
						#mm.(mm:INTEGER & mm>0 & (pos|->mm):nfa_marks & (neg|->-mm):nfa_marks) &
						{pos, neg} <: eps_closure_simple(states)
						=>
						eps_closure_simple({pos, neg}) /<: eps_closure(states)) &
		
			nfa_end_trans : POW(NATURAL) * INTEGER +-> POW(NATURAL) &
			!(states, value).(states:POW(NATURAL) & states<:nfa_states & value:INTEGER => nfa_end_trans(states, value) = eps_closure(ran( states * { ii | #(ll, rr).(ll:INTEGER & rr:INTEGER & ii=(ll, rr) & ii:interval & ll<=value & value<=rr) } <| nfa_transitions ))) &
			nfa_end_path : POW(NATURAL) * input +-> POW(NATURAL) &
			!(start, data).(start<:NATURAL & start<:nfa_states & data:input & data=[] => nfa_end_path(start, data) = eps_closure(start)) &
			!(start, data).(start<:NATURAL & start<:nfa_states & data:input & data/=[] => nfa_end_path(start, data) = nfa_end_path(nfa_end_trans(eps_closure(start),first(data)),tail(data))) &
			nfa_end : POW(NATURAL) * input +-> POW(INTEGER) &
			!(states, data).(states<:NATURAL & states<:nfa_states & data:input => nfa_end(states, data) = ran( nfa_end_path(states, data) <| nfa_finals ))
		)
	END ;

	/*
	* Ajoute 2 marques opposées dans l'automate.
	* Les marques représentent un opérateur de restriction (-) dans une expression régulière.
	* L'état state_pos sera marqué positivement et l'état state_neg sera marqué négativement.
	*/
	NFA_AddMark(state_pos, state_neg, mark) =
	PRE
		state_pos : NATURAL & state_pos : nfa_states &
		state_neg : NATURAL & state_neg : nfa_states &
		mark : INTEGER &
		
		state_pos /= state_neg &		/* state_pos différent de state_neg */
		mark > 0 & mark /= -mark &		/* mark est positif non nul (=> il existe une valeur opposée (négative)) */
		
		{state_pos} <| nfa_marks = {} &		/* state_pos n'est pas déjà marqué */
		{state_neg} <| nfa_marks = {} &		/* state_neg n'est pas déjà marqué */
		nfa_marks |> {mark} = {} &		/* La marque positive n'est pas présente */
		nfa_marks |> {-mark} = {} &		/* La marque négative n'est pas présente */
		
		card({state_pos}*nfa_transition <| nfa_transitions) = 1 &	/* une seule transition part de state_pos */
		card({state_pos}*epsilon <| nfa_transitions) = 1 &		/* et c'est une epsilon transition */
		card({state_neg}*nfa_transition <| nfa_transitions) = 0		/* Aucune transition ne part de state_neg */
	THEN
		nfa_marks, eps_closure, nfa_end_trans, nfa_end_path, nfa_end
		:(
			nfa_marks =  nfa_marks$0 \/ {state_pos|->mark} \/ {state_neg|->-mark} &
			!mm.(	mm:ran(nfa_marks) & mm>0 => card(nfa_marks|>{mm}) = 1 & card(nfa_marks|>{-mm}) = 1 ) &

			/*
			* Réutilisation des hypothèses de l'invariant
			*/
			eps_closure : POW(NATURAL) +-> POW(NATURAL) &
			!states.(states:POW(NATURAL) & states<:nfa_states => eps_closure(states) <: eps_closure_simple(states)) &
			!(pos, neg, states).(	states:POW(NATURAL) & states<:nfa_states &
						pos:NATURAL & neg:NATURAL & pos:nfa_states & neg:nfa_states &
						#mm.(mm:INTEGER & mm>0 & (pos|->mm):nfa_marks & (neg|->-mm):nfa_marks) &
						{pos, neg} <: eps_closure_simple(states)
						=>
						eps_closure_simple({pos, neg}) /<: eps_closure(states)) &
		
			nfa_end_trans : POW(NATURAL) * INTEGER +-> POW(NATURAL) &
			!(states, value).(states:POW(NATURAL) & states<:nfa_states & value:INTEGER => nfa_end_trans(states, value) = eps_closure(ran( states * { ii | #(ll, rr).(ll:INTEGER & rr:INTEGER & ii=(ll, rr) & ii:interval & ll<=value & value<=rr) } <| nfa_transitions ))) &
			nfa_end_path : POW(NATURAL) * input +-> POW(NATURAL) &
			!(start, data).(start<:NATURAL & start<:nfa_states & data:input & data=[] => nfa_end_path(start, data) = eps_closure(start)) &
			!(start, data).(start<:NATURAL & start<:nfa_states & data:input & data/=[] => nfa_end_path(start, data) = nfa_end_path(nfa_end_trans(eps_closure(start),first(data)),tail(data))) &
			nfa_end : POW(NATURAL) * input +-> POW(INTEGER) &
			!(states, data).(states<:NATURAL & states<:nfa_states & data:input => nfa_end(states, data) = ran( nfa_end_path(states, data) <| nfa_finals ))
		)
	END
END
