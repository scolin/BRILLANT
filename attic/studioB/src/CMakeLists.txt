cmake_minimum_required (VERSION 2.6)

project (studioB)

find_package(PkgConfig)
pkg_check_modules(GTKMM gtkmm-2.4)

link_directories(
    ${GTKMM_LIBRARY_DIRS}  )

include_directories(
    ${GTKMM_INCLUDE_DIRS}  )

add_executable(studioB-linux
	annexes.cc
	B.cc
	editeurB.cc
	fenetre.cc
	#main2.cc
	main.cc
	notebookB.cc
	pageEditeurB.cc
)

target_link_libraries(studioB-linux
    ${GTKMM_LIBRARIES}  )
