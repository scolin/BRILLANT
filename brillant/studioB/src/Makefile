exec = studioB-linux
CC = g++

all: main.o fenetre.o editeurB.o notebookB.o pageEditeurB.o B.o annexes.o
	$(CC) -o ./$(exec) main.o fenetre.o editeurB.o notebookB.o pageEditeurB.o annexes.o B.o `pkg-config gtkmm-2.0 --cflags --libs`  -Wno-deprecated
	mv $(exec) ../bin

main.o: main.cc
	$(CC) -c -o main.o main.cc `pkg-config gtkmm-2.0 --cflags` -Wno-deprecated

fenetre.o: fenetre.cc
	$(CC) -c -o fenetre.o fenetre.cc `pkg-config gtkmm-2.0 --cflags`  -Wno-deprecated

editeurB.o : editeurB.cc
	$(CC) -c -o editeurB.o editeurB.cc `pkg-config gtkmm-2.0 --cflags`  -Wno-deprecated

notebookB.o : notebookB.cc
	$(CC) -c -o notebookB.o notebookB.cc `pkg-config gtkmm-2.0 --cflags` -Wno-deprecated

pageEditeurB.o: pageEditeurB.cc
	$(CC) -c -o pageEditeurB.o pageEditeurB.cc `pkg-config gtkmm-2.0 --cflags` -Wno-deprecated

B.o : B.cc
	$(CC) -c -o B.o B.cc `pkg-config gtkmm-2.0 --cflags` -Wno-deprecated

annexes.o : annexes.cc
	$(CC) -c -o annexes.o annexes.cc `pkg-config gtkmm-2.0 --cflags` -Wno-deprecated

clean:
	@ rm -f *.o $(exec) 


