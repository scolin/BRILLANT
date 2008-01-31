/*Client-Server problem from Giorgio Delzanno and Tevfik Bultan
"Constraint-based verification of client-server protocols"*/
MACHINE
   ClientServerCC
SETS
   bbool={tt,ff};
   pID;
   cLIENTSTATUS={null,waitE,waitS,exclusive,shared};
   sERVERSTATUS={idle,serveE,serveS,invE,grantE,grantS}
VARIABLES
   server,
   rdclient,
   ex
INVARIANT
   server:sERVERSTATUS &
   rdclient:pID-->cLIENTSTATUS &
   ex:bbool &
   (!(p1,p2).((p1:pID & p2:pID & rdclient(p1)=exclusive)=>
   rdclient(p2)/=shared)) &
   (!(p1,p2).((p1:pID & p2:pID & rdclient(p1)=exclusive & rdclient(p2)=exclusive)=>
   p1=p2)) 
INITIALISATION
   server:=idle||
   rdclient:=pID*{null}||
   ex:=ff
OPERATIONS
/*Client sends a request for exclusive access to server*/
    reqe=
       ANY p WHERE p:pID  & rdclient(p)=null & server=idle  THEN
           server:=serveE||
           rdclient:=rdclient<+{p|->waitE}
       END;
/*Client sends a request for shared access to server*/
   reqs=
       ANY p WHERE p:pID & rdclient(p)=null & server=idle THEN
           server:=serveS||
           rdclient:=rdclient<+{p|->waitS}
       END;     
/*The server sends an invalidation broadcast to all clients in state shared.
All sharers react to the braodcast downgrading their access rights.*/
   invs=
       ANY p WHERE server=serveE & p:pID & rdclient(p)=shared THEN
           server:=invE||
           rdclient:=dom(rdclient|>{shared})*{null}\/
                     dom(rdclient|>{null})*{null}\/
                     dom(rdclient|>{waitE})*{waitE}\/
                     dom(rdclient|>{waitS})*{waitS}\/
                     dom(rdclient|>{exclusive})*{exclusive}
       END;
/*If there is still a client in exclusive state, it sends him the 
invalidation message. On reception, the client with exclusive 
access downgrades it to null and the server grants exclusive access.*/
   inve=
       ANY p WHERE p:pID & server=invE & ex=tt & rdclient(p)=exclusive THEN
           server:=grantE||
           rdclient:=rdclient<+{p|->null}||
           ex:=ff    
       END;
/*If there is still a client in exclusive state, it sends him the invalidation
message. On reception, the client with exclusive access downgrades it to null 
and the server grants shared access.*/
   inv=
       ANY p WHERE p:pID & server=serveS & rdclient(p)=exclusive & ex=tt THEN
         server:=grantS||
         rdclient:=rdclient<+{p|->null}||
         ex:=ff
       END;
/*If there is not a client in state Exclusive, the server immediately grants 
exclusive access.*/
   nonexE=
       SELECT ex=ff & server=invE  THEN
           server:=grantE
       END;
/*If there is not a client in state Exclusive,the server immediately grants 
shared access.*/
   nonexS=
       SELECT ex=ff & server=serveS  THEN
           server:=grantS
       END;
/*The client manipulates in state Exlussive*/
   grante=
       ANY p WHERE p:pID & server=grantE & rdclient(p)=waitE THEN
           server:=idle||
           rdclient:=rdclient<+{p|->exclusive}||
           ex:=tt
       END;
/*The client shares data.*/
   grants=
       ANY p WHERE p:pID & server=grantS & rdclient(p)=waitS THEN
            server:=idle||
           rdclient:=rdclient<+{p|->shared}
       END;
/*The client in state Shared want to exclussive access. */
   sharedreqe=
       ANY p WHERE p:pID  & rdclient(p)=shared & server=idle  THEN
           server:=serveE||
           rdclient:=rdclient<+{p|->waitE}
       END
END