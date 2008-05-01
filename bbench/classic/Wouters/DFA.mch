/*
* DFA est un automate à état fini non-déterministe
* L'automate à donc un nombre fini d'état. Cela est représenté par le paramètre de la machine donnant le nombre maximum d'états.
*/

MACHINE DFA(dfa_size_max)
CONSTRAINTS
	dfa_size_max : INTEGER & dfa_size_max > 0

SEES
	FA, NFA

CONSTANTS
	dfa_transition
PROPERTIES
	/*
	* nfa_transition est l'ensemble des valeurs possibles pour un arc d'une transition dans un automate déterministe.
	*/
	dfa_transition <<: INTEGER * INTEGER &
	dfa_transition = interval




VARIABLES
	dfa_states, dfa_finals, dfa_transitions,
	dfa_end_trans, dfa_end_path, dfa_end
INVARIANT
	/*
	* dfa_states est l'ensemble des états de l'automate. C'est un sous-ensemble de NATURAL.
	* On construit cet ensemble au fur et à mesure de telle sorte que les états sont tous numérotés à la suite à partir de 0
	*/ 
	dfa_states <: NATURAL &
	(dfa_states /= {} => dfa_states = 0..(card(dfa_states)-1)) &

	/*
	* dfa_finals est une relation entre les états de l'automate et l'ID du symbole (terminal d'une grammaire) accepté à cet état.
	* Si le couple (state|->sid) appartient à la relation, alors l'état state est un état final de l'automate qui reconnait alors à ce stade le terminal sid.
	* C'est une relation car un même état peut être final par rapport à plusieurs symboles (terminal de grammaire).
	*/
	dfa_finals : NATURAL <-> INTEGER &
	dom(dfa_finals) <: dfa_states &

	/*
	* dfa_transitions représente les transitions entre les états.
	* Le couple ((start, value)|->end) appartenant à la relation indique qu'une transition depuis l'état start vers l'état end est possible avec une valeur value en entrée.
	* Le domaine du domaine, c'est à dire les états dont l'arcs est sortant est un sous-ensemble de celui des états
	* Le codomaine est l'ensemble des états possédant une transition entrante
	*/
	dfa_transitions : (NATURAL * dfa_transition) +-> NATURAL &
	dom(dom(dfa_transitions)) <: dfa_states &
	ran(dfa_transitions) <: dfa_states &
	
	/*
	* Transition d'un ensemble d'états à partir d'une valeur en entrée
	* Ensemble des intervals contenant la valeur en entrée
	*	{ ii | #(ll, rr).(ll:INTEGER & rr:INTEGER & ii=(ll, rr) & ii:interval & ll<=value & value<=rr) }
	*/
	dfa_end_trans : POW(NATURAL) * INTEGER +-> POW(NATURAL) &
	!(states, value).(	states:POW(NATURAL) & states<:dfa_states & value:INTEGER
						=> dfa_end_trans(states, value) = ran( states * { ii | #(ll, rr).(ll:INTEGER & rr:INTEGER & ii=(ll, rr) & ii:interval & ll<=value & value<=rr) } <| dfa_transitions )
	) &
	
	/*
	* Transition d'un ensemble d'états à partir d'une séquence en entrée.
	* Simule l'ensemble des chemins possible dans l'automate pour une entrée donnée.
	* La fonction associe à l'ensemble des états de départ l'ensemble des états accessibles dans l'automate pour l'entrée donnée.
	* La fonction est définie récursivement à l'aide de la fonction de transition au dessus.
	* La récursivité s'arrête lorsque la séquence en entrée est vide.
	* NOTE : Pour chaque état : pour tout couple de transition, les intervalles doivent être soit égaux ou avoir une intersection vide pour que l'automate soit déterministe.
	* Cette contrainte n'est pas imposée ici. Par conséquent, les propriétés ici sont pour la fonction de transition sont similaires à celles pour un automate non-déterministe.
	*/
	dfa_end_path : POW(NATURAL) * input +-> POW(NATURAL) &
	!(start, data).(	start<:NATURAL & start<:dfa_states & data:input & data=[]
						=>
						dfa_end_path(start, data) = start
	) &
	!(start, data).(	start<:NATURAL & start<:dfa_states & data:input & data/=[]
						=>
						dfa_end_path(start, data) = dfa_end_path(
										dfa_end_trans(
												start,
												first(data)
										),
										tail(data)
									)
	) &
	
	/*
	* Simulation de l'automate au regard des symboles reconnus
	* La fonction associe à un ensemble d'états de depart et à une séquence en entrée donnée les ID des symboles reconnus.
	*/
	dfa_end : POW(NATURAL) * input +-> POW(INTEGER) &
	!(states, data).(	states<:NATURAL & states<:dfa_states & data:input
						=>
						dfa_end(states, data) = ran( dfa_end_path(states, data) <| dfa_finals )
	)


INITIALISATION
	dfa_states, dfa_finals, dfa_transitions,
	dfa_end_trans, dfa_end_path, dfa_end
	:(
		dfa_states = {} &
		dfa_finals = {} &
		dfa_transitions = {} &

		dfa_end_trans : POW(NATURAL) * INTEGER +-> POW(NATURAL) &
		!(states, value).(states:POW(NATURAL) & states<:dfa_states & value:INTEGER => dfa_end_trans(states, value) = ran( states * { ii | #(ll, rr).(ll:INTEGER & rr:INTEGER & ii=(ll, rr) & ii:interval & ll<=value & value<=rr) } <| dfa_transitions )) &
		
		dfa_end_path : POW(NATURAL) * input +-> POW(NATURAL) &
		!(start, data).(start<:NATURAL & start<:dfa_states & data:input & data=[] => dfa_end_path(start, data) = start) &
		!(start, data).(start<:NATURAL & start<:dfa_states & data:input & data/=[] => dfa_end_path(start, data) = dfa_end_path(dfa_end_trans(start, first(data)), tail(data))) &
		
		dfa_end : POW(NATURAL) * input +-> POW(INTEGER) &
		!(states, data).(states<:NATURAL & states<:dfa_states & data:input => dfa_end(states, data) = ran( dfa_end_path(states, data) <| dfa_finals ))
	)


OPERATIONS
	/*
	* Ajout à l'automate d'un nouvel état.
	* Le numéro du nouvel état est retourné.
	*/
	state <-- DFA_AddState =
	PRE
		card(dfa_states) < dfa_size_max &
		card(dfa_states) /: dfa_states
	THEN
		state,
		dfa_states, dfa_end_trans, dfa_end_path, dfa_end
		:(
			state = card(dfa_states$0) &
			dfa_states = dfa_states$0 \/ {state} &
			dfa_states = 0..card(dfa_states$0) &
			
			/*
			* Réutilisation des hypothèses de l'invariant
			*/
			dfa_end_trans : POW(NATURAL) * INTEGER +-> POW(NATURAL) &
			!(states, value).(states:POW(NATURAL) & states<:dfa_states & value:INTEGER => dfa_end_trans(states, value) = ran( states * { ii | #(ll, rr).(ll:INTEGER & rr:INTEGER & ii=(ll, rr) & ii:interval & ll<=value & value<=rr) } <| dfa_transitions )) &
		
			dfa_end_path : POW(NATURAL) * input +-> POW(NATURAL) &
			!(start, data).(start<:NATURAL & start<:dfa_states & data:input & data=[] => dfa_end_path(start, data) = start) &
			!(start, data).(start<:NATURAL & start<:dfa_states & data:input & data/=[] => dfa_end_path(start, data) = dfa_end_path(dfa_end_trans(start, first(data)), tail(data))) &
		
			dfa_end : POW(NATURAL) * input +-> POW(INTEGER) &
			!(states, data).(states<:NATURAL & states<:dfa_states & data:input => dfa_end(states, data) = ran( dfa_end_path(states, data) <| dfa_finals ))
		)
	END ;

	/*
	* Spécifie l'ID d'un symbol et un état.
	* L'état spécifié devient ainsi un état final de l'automate, l'automate reconnaissant alors à cet état le symbol.
	*/
	DFA_AddFinal(state, sid) =
	PRE
		state : dfa_states &
		sid : INTEGER
	THEN
		dfa_finals, dfa_end
		:(
			dfa_finals = dfa_finals$0 \/ {state |-> sid} &
			/*
			* Réutilisation des hypothèses de l'invariant
			*/
			dfa_end : POW(NATURAL) * input +-> POW(INTEGER) &
			!(states, data).(states<:NATURAL & states<:dfa_states & data:input => dfa_end(states, data) = ran( dfa_end_path(states, data) <| dfa_finals ))
		)
	END ;

	/*
	* Ajoute une transition à l'automate.
	* La transition part de l'état start pour arrivé à l'état end et a pour valeur value.
	*/
	DFA_AddTransition(start, end, value) =
	PRE
		start : dfa_states &
		end : dfa_states &
		value : dfa_transition &
		{start |-> value} <| dfa_transitions = {}
	THEN
		dfa_transitions, dfa_end_trans, dfa_end_path, dfa_end
		:(
			dfa_transitions = dfa_transitions$0 \/ {(start|->value)|->end} &

			/*
			* Réutilisation des hypothèses de l'invariant
			*/
			dfa_end_trans : POW(NATURAL) * INTEGER +-> POW(NATURAL) &
			!(states, value).(states:POW(NATURAL) & states<:dfa_states & value:INTEGER => dfa_end_trans(states, value) = ran( states * { ii | #(ll, rr).(ll:INTEGER & rr:INTEGER & ii=(ll, rr) & ii:interval & ll<=value & value<=rr) } <| dfa_transitions )) &
		
			dfa_end_path : POW(NATURAL) * input +-> POW(NATURAL) &
			!(start, data).(start<:NATURAL & start<:dfa_states & data:input & data=[] => dfa_end_path(start, data) = start) &
			!(start, data).(start<:NATURAL & start<:dfa_states & data:input & data/=[] => dfa_end_path(start, data) = dfa_end_path(dfa_end_trans(start, first(data)), tail(data))) &
		
			dfa_end : POW(NATURAL) * input +-> POW(INTEGER) &
			!(states, data).(states<:NATURAL & states<:dfa_states & data:input => dfa_end(states, data) = ran( dfa_end_path(states, data) <| dfa_finals ))
		)
	END ;

	/*
	* Construit l'automate déterministe à partir de l'automate non-déterministe.
	* Les deux automates doivent finalement reconnaitre le même langage.
	* L'automate fini doit être vide au départ.
	*/
	DFA_ConstructFromNFA =
	PRE
		dfa_states = {}
	THEN
		dfa_states, dfa_finals, dfa_transitions,
		dfa_end_trans, dfa_end_path, dfa_end
		:(
			/*
			* Réutilisation des hypothèses de l'invariant
			*/
			dfa_states <: NATURAL &
			(dfa_states /= {} => dfa_states = 0..(card(dfa_states)-1)) &

			dfa_finals : NATURAL <-> INTEGER &
			dom(dfa_finals) <: dfa_states &

			dfa_transitions : (NATURAL * dfa_transition) +-> NATURAL &
			dom(dom(dfa_transitions)) <: dfa_states &
			ran(dfa_transitions) <: dfa_states &
			
			dfa_end_trans : POW(NATURAL) * INTEGER +-> POW(NATURAL) &
			!(states, value).(states:POW(NATURAL) & states<:dfa_states & value:INTEGER => dfa_end_trans(states, value) = ran( states * { ii | #(ll, rr).(ll:INTEGER & rr:INTEGER & ii=(ll, rr) & ii:interval & ll<=value & value<=rr) } <| dfa_transitions )) &
		
			dfa_end_path : POW(NATURAL) * input +-> POW(NATURAL) &
			!(start, data).(start<:NATURAL & start<:dfa_states & data:input & data=[] => dfa_end_path(start, data) = start) &
			!(start, data).(start<:NATURAL & start<:dfa_states & data:input & data/=[] => dfa_end_path(start, data) = dfa_end_path(dfa_end_trans(start, first(data)), tail(data))) &
		
			dfa_end : POW(NATURAL) * input +-> POW(INTEGER) &
			!(states, data).(states<:NATURAL & states<:dfa_states & data:input => dfa_end(states, data) = ran( dfa_end_path(states, data) <| dfa_finals )) &
			
			/*
			* Propriétés fondamentales d'équivalence entre les automates :
			* => Même ensemble de symboles reconnus
			* => Pour chaque entrée, les resultats sont égaux
			*/
			ran(dfa_finals) = ran(nfa_finals) &
			!data.(data:input => dfa_end({0}, data) = nfa_end({0}, data))
		)
	END
END
